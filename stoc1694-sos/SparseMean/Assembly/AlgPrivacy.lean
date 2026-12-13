import SparseMean.Bit.Cited
import SparseMean.Assembly.Pipeline
import SparseMean.Assembly.SamplerDP
import SparseMean.Assembly.RadiusCoins

/-!
# The algorithm over abstract components, and its privacy (`ASSEMBLY_PLAN.md`, items A3, A4)

`alg C : Inst × List Bool → List ℚ` is the algorithm of Theorem 10.1 for a record `C : Parts` of
abstract components (plain functions, no specification inside the structure). The solver-based
implementations instantiate `C` later and prove the specification hypotheses used here.

## The algorithm (`alg`, `algCore`)

On the input `((k, d, R, ε, α, β), ℓ₀, recs)` with `n = recs.length`:
0. if `C.valid p n = false`, output `[]`;
1. the constants `c = C.cst p ℓ₀ n` and the normalized records `Y = recs.map (C.norm c)`;
2. the sketch `sk = C.sketch c r₀` from the first `C.m c * d` coins `r₀`;
3. the coarse index `j₁ = radiusDraw (C.w₁ c) (ivOf (C.prof₁ c sk Y) (C.thr₁ c) (C.J₁ c) (C.L₁ c))
   (C.q₁ c) (C.b₁ c) r₁` from the next `q₁ + b₁` coins;
4. the fine index `j₂`, the same with the fine components (the profile `C.prof₂ c sk j₁` may depend
   on `j₁`), from the next `q₂ + b₂` coins;
5. the radius `L̂ = C.Lhat c j₁ j₂`, and the sampler output `θ = C.S (((c, sk, L̂), Y), r₃)`, where
   `r₃` is the prefix of length `C.coinsS ((c, sk, L̂), Y)` of the remaining coins;
6. the output `C.dec c sk L̂ θ`.

`ivOf g thr J L l` is the interval form `(start, length)` of `radiusSet` (`mem_radiusSet_iff`):
`[firstBelow g (thr + l/8) J, min (firstStrictBelow g (thr - l/8) J) J]`, and `[0, J]` at the top
level.

## Main results

* `lawOf_alg`: on valid inputs with enough coins (`CoinsEnough`), `lawOf (alg C) coinsN x` is the
  `pipeline` of `Pipeline.lean`: sketch law, two `radiusLaw`s, the sampler law
  `HKMNScore.lawOf C.S C.coinsS`, and decoding. The coin string is cut with `coins_take_drop` and
  `coins_map_take`.
* `alg_dp`: for valid parameters, every `n` and `ℓ₀`, under the stage hypotheses `Parts.Coarse`,
  `Parts.Fine` (`RadStage`: `ProfileHyp`, `γ + δ ≤ 1/16`, the level weights, `p₀`, bit counts) and
  `Parts.Samp` (`SamplerStage`: the `Concl`-type envelope, sensitivity `1`, a finite good set),
  `lawOf (alg C) coinsN (p, ℓ₀, records X)` is pure differentially private under `QNeighbor` with
  `ε_tot = (9a₁/4 + 4τ₁ + 2ζ₁) + (9a₂/4 + 4τ₂ + 2ζ₂) + (2c + 2ε'')`.
* `alg_dp_invalid`: on invalid parameters the law is `PMF.pure []`, private for every `ε ≥ 0`.
* `alg_dp_le`: both cases together, at any `ε ≥ ε_tot`, `ε ≥ 0`.
* `budget_eq`, `budget_le`: with `a = ε/18`, `τ = ε/32`, `ζ = ε/64`, `ε'' = ε/(8(Cp+1))`,
  `c = Cp ε''`, `ε_tot = 13ε/16 ≤ ε`.
* `samplerStage_of_concl`: the conclusion of `HKMNScore.Concl` at one public input, with a finite
  grid and sensitivity `1`, gives `SamplerStage` (the shapes agree definitionally).

## Choices not fixed by the plan (the simplest ones)

* **No record-length test.** `C.norm` is applied to every record and is expected to pad/truncate
  to length `d` (`normRec` is the intended instance: scaling by `2^{-ℓ₀}`, padding/truncation, `ℓ∞`
  zeroing at a threshold). Validity depends only on the parameters and `n`.
* **The constants** `C.cst p ℓ₀ n` may depend on `ℓ₀` (public, shared by neighbors).
* **Fine-stage shape.** `J₂, L₂, thr₂, w₂, q₂, b₂` depend on the constants only; only the fine
  profile `prof₂ c sk j₁` depends on the coarse index. So the coin blocks have fixed sizes
  `m·d`, `q₁ + b₁`, `q₂ + b₂`, and then the sampler's (data-dependent) count.
* **Decoder input.** The decoder receives `(c, sk, L̂, θ)`. To fit `pipeline`'s post-processing
  `f : α → δ → ω`, the last stage's law `law₃` is the sampler law paired with `L̂`.
* **Coin requirement** (`CoinsEnough`): for every valid input `x`, every sketch `sk` and all
  indices `j₁, j₂`, `m·d + (q₁ + b₁) + (q₂ + b₂) + coinsS((c, sk, Lhat c j₁ j₂), Y) ≤ coinsN |x|`.
  The instantiation should clamp `Lhat` to the index range, so that this is a uniform bound.
* **Sampler budget.** `Parts.Samp c cS ε''` allows each public input its own `(e, c')` with
  `c' + e ≤ cS + ε''` (the `HKMNScore.eps` is rational, while `Cp` is real).
* **Exact profiles** are existential, per sketch (and coarse index): any `f` with `ProfileHyp` for
  `QNeighbor` on `Data n d` composed with the normalization will do.
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean.Bit

/-! ### Interval form of the approximate level sets -/

/-- The interval `(start, length)` of the approximate level set `radiusSet` at level `l`:
`[firstBelow g (thr + l/8) J, min (firstStrictBelow g (thr - l/8) J) J]`, and `[0, J]` at the top
level. -/
def ivOf (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) (l : Fin (L + 1)) : ℕ × ℕ :=
  if l = Fin.last L then (0, J + 1)
  else
    (firstBelow g (thr + ((l : ℕ) : ℚ) / 8) J,
      min (firstStrictBelow g (thr - ((l : ℕ) : ℚ) / 8) J) J + 1 -
        firstBelow g (thr + ((l : ℕ) : ℚ) / 8) J)

theorem mem_radiusSet_iff {D : Type*} (g : D → ℕ → ℚ) (thr : ℚ) (J L : ℕ) (x : D)
    (l : Fin (L + 1)) (j : Fin (J + 1)) :
    j ∈ radiusSet g thr J L x l ↔ InIv (ivOf (g x) thr J L l) j := by
  have hj := j.isLt
  by_cases hl : l = Fin.last L
  · have hjJ : (j : ℕ) ≤ J := by omega
    simp [radiusSet, ivOf, hl, InIv, hjJ]
  · rw [mem_radiusSet_of_ne (g := g) hl]
    simp only [ivOf, hl, ite_false, InIv]
    omega

theorem ivOf_inRange (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) (l : Fin (L + 1)) :
    (ivOf g thr J L l).1 + (ivOf g thr J L l).2 ≤ J + 1 := by
  by_cases hl : l = Fin.last L
  · simp [ivOf, hl]
  · obtain ⟨-, h2, -, -⟩ := firstBelow_spec g (thr + ((l : ℕ) : ℚ) / 8) J
    simp only [ivOf, hl, ite_false]
    omega

/-! ### One radius stage -/

/-- The hypotheses on one radius stage: the profile hypotheses (`ProfileHyp`, with exact profile
`f` and approximate values `g`), `γ + δ ≤ 1/16`, the range `nb + |thr| ≤ L/8`, the level weights
within `e^{±τ}` of `levelWeight a L`, the lower bound `p₀` on the nonempty levels' probabilities,
and the bit counts `q` (level) and `bb` (index). -/
structure RadStage {D : Type*} (Adj : D → D → Prop) (J L : ℕ) (thr : ℚ) (w : Fin (L + 1) → ℚ)
    (q bb : ℕ) (g : D → ℕ → ℚ) (f : D → ℕ → ℝ) (nb δ γ a τ ζ p₀ : ℝ) : Prop where
  profile : ProfileHyp Adj J nb δ γ f g
  slack : γ + δ ≤ 1 / 16
  range : nb + |(thr : ℝ)| ≤ (L : ℝ) / 8
  a_pos : 0 < a
  τ_nonneg : 0 ≤ τ
  weight_lo : ∀ l : Fin (L + 1), Real.exp (-τ) * levelWeight a L l ≤ (w l : ℝ)
  weight_hi : ∀ l : Fin (L + 1), (w l : ℝ) ≤ Real.exp τ * levelWeight a L l
  level_lo : ∀ x (l : Fin (L + 1)), 0 < (ivOf (g x) thr J L l).2 →
    p₀ ≤ levelProb w (ivOf (g x) thr J L) l
  ζ_nonneg : 0 ≤ ζ
  ζ_le : ζ ≤ 2
  level_bits : ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ ≤ ζ / 4 * p₀
  index_bits : (((J + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ bb)⁻¹ ≤ ζ / 4

/-- **Privacy of one radius stage**: `(9a/4 + 4τ + 2ζ, 0)`. -/
theorem RadStage.dp {D : Type*} {Adj : D → D → Prop} {J L : ℕ} {thr : ℚ}
    {w : Fin (L + 1) → ℚ} {q bb : ℕ} {g : D → ℕ → ℚ} {f : D → ℕ → ℝ} {nb δ γ a τ ζ p₀ : ℝ}
    (h : RadStage Adj J L thr w q bb g f nb δ γ a τ ζ p₀) :
    Cslib.Privacy.DifferentiallyPrivate Adj (fun x => radiusLaw w (ivOf (g x) thr J L) q bb)
      (9 * a / 4 + 4 * τ + 2 * ζ) 0 := by
  have hLH := radiusLevelHyp' h.profile thr h.range h.a_pos h.τ_nonneg h.slack
    (ĉ := fun _ l => (w l : ℝ)) (fun _ l => h.weight_lo l) (fun _ l => h.weight_hi l)
  have hc : CoinHyp (fun (_ : D) l => (w l : ℝ)) (radiusSet g thr J L) (fun _ => w)
      (fun x => ivOf (g x) thr J L) :=
    ⟨fun _ _ => rfl, fun x l j => mem_radiusSet_iff g thr J L x l j,
      fun x l => ivOf_inRange (g x) thr J L l⟩
  have := radiusCoins_dp hLH hc (q := q) (b := bb) (p₀ := p₀) h.level_lo h.ζ_nonneg h.ζ_le
    h.level_bits h.index_bits
  rw [ceil_nine] at this
  have heq : a * ((9 : ℕ) : ℝ) / 4 + 4 * τ + 2 * ζ = 9 * a / 4 + 4 * τ + 2 * ζ := by
    push_cast
    ring
  rw [heq] at this
  exact this

/-! ### The sampler stage -/

/-- The `Concl`-type law conditions for the sampler at one public input: a finite good set, the
law vanishes off it, and on it the law is within `e^{±c}` of `e^{-ε σ} / Z`; the score has
sensitivity `1` on the good set. -/
structure SamplerStage {D Ω : Type*} (Adj : D → D → Prop) (law : D → PMF Ω) (good : Ω → Prop)
    (σ : D → Ω → ℝ) (ε c : ℝ) : Prop where
  finite : Set.Finite {θ | good θ}
  eps_nonneg : 0 ≤ ε
  supp : ∀ Y θ, ¬ good θ → law Y θ = 0
  env : ∀ Y θ, good θ →
    ENNReal.ofReal (Real.exp (-c) * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y)) ≤ law Y θ ∧
      law Y θ ≤ ENNReal.ofReal (Real.exp c * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y))
  sens : ∀ ⦃Y Y'⦄, Adj Y Y' → ∀ θ, good θ → |σ Y θ - σ Y' θ| ≤ 1

/-- The sampler's likelihood ratio `e^{2c + 2ε}` (`sampler_ratio_le`). -/
theorem SamplerStage.ratio {D Ω : Type*} {Adj : D → D → Prop} {law : D → PMF Ω}
    {good : Ω → Prop} {σ : D → Ω → ℝ} {ε c : ℝ} (h : SamplerStage Adj law good σ ε c)
    {Y Y' : D} (hY : Adj Y Y') (θ : Ω) :
    law Y θ ≤ ENNReal.ofReal (Real.exp (2 * c + 2 * ε)) * law Y' θ :=
  sampler_ratio_le h.finite h.eps_nonneg h.supp h.env h.sens hY θ

/-- **From `HKMNScore.Concl`.** At one public input `p`, the conclusion of `thm:hkmn-pure`
(support on the grid points of `Θ`, the envelope `e^{±Cp ε}`), a finite grid, and sensitivity `1`
of the score give `SamplerStage` with good set the grid points of `Θ`, `ε = I.eps p` and
`c = Cp · I.eps p`. -/
theorem samplerStage_of_concl {P Rec : Type} (I : HKMNScore P Rec)
    (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ) (γ₅ : P → ℚ)
    (Cp : ℝ) (p : P)
    (hfin : Set.Finite
      {θ : List ℚ | OnGrid (I.dim p) (γ₅ p) θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p})
    (heps : 0 ≤ (I.eps p : ℝ))
    (hlaw : ∀ Y : List Rec,
      (∀ θ ∈ (HKMNScore.lawOf S coins (p, Y)).support,
        OnGrid (I.dim p) (γ₅ p) θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p) ∧
      ∀ θ : List ℚ, OnGrid (I.dim p) (γ₅ p) θ → vecOfList (I.dim p) θ ∈ I.Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * I.eps p)) * I.weight p Y θ /
            I.normalizer p Y (γ₅ p)) ≤ HKMNScore.lawOf S coins (p, Y) θ ∧
          HKMNScore.lawOf S coins (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * I.eps p) *
            I.weight p Y θ / I.normalizer p Y (γ₅ p)))
    (hsens : ∀ Y Y', ReplaceOne Y Y' → ∀ θ ∈ I.Theta p,
      |I.score p Y θ - I.score p Y' θ| ≤ 1) :
    SamplerStage ReplaceOne (fun Y => HKMNScore.lawOf S coins (p, Y))
      (fun θ => OnGrid (I.dim p) (γ₅ p) θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p)
      (fun Y θ => I.score p Y (vecOfList (I.dim p) θ)) (I.eps p) (Cp * I.eps p) where
  finite := hfin
  eps_nonneg := heps
  supp Y θ hg := (PMF.apply_eq_zero_iff _ _).2 fun hm => hg ((hlaw Y).1 θ hm)
  env Y θ hg := (hlaw Y).2 θ hg.1 hg.2
  sens Y Y' h _ hg := hsens Y Y' h _ hg.2

/-! ### The components -/

/-- The abstract components of the algorithm. `Cst` is the type of the public constants, `Sk` the
type of sketches and `Rec` the type of normalized records. -/
structure Parts (Cst Sk Rec : Type) where
  /-- The parameter tests, on the parameters and the number `n` of records. -/
  valid : Params → ℕ → Bool
  /-- The public constants, from the parameters, `ℓ₀` and `n`. -/
  cst : Params → ℕ → ℕ → Cst
  /-- The per-record normalization (scaling by `2^{-ℓ₀}`, padding/truncation to length `d`,
  `ℓ∞` zeroing). -/
  norm : Cst → List ℤ → Rec
  /-- The sketch dimension `m`; the sketch reads `m · d` coins. -/
  m : Cst → ℕ
  /-- The sketch from its coins. -/
  sketch : Cst → List Bool → Sk
  /-- Coarse radius stage: indices `0, …, J₁`, levels `0, …, L₁`, threshold, level weights `ĉ`,
  level bits, index bits, approximate profile values. -/
  J₁ : Cst → ℕ
  L₁ : Cst → ℕ
  thr₁ : Cst → ℚ
  w₁ : (c : Cst) → Fin (L₁ c + 1) → ℚ
  q₁ : Cst → ℕ
  b₁ : Cst → ℕ
  prof₁ : Cst → Sk → List Rec → ℕ → ℚ
  /-- Fine radius stage, the same; its profile may depend on the coarse index. -/
  J₂ : Cst → ℕ
  L₂ : Cst → ℕ
  thr₂ : Cst → ℚ
  w₂ : (c : Cst) → Fin (L₂ c + 1) → ℚ
  q₂ : Cst → ℕ
  b₂ : Cst → ℕ
  prof₂ : Cst → Sk → ℕ → List Rec → ℕ → ℚ
  /-- The selected radius `L̂` from the coarse and fine indices. -/
  Lhat : Cst → ℕ → ℕ → ℚ
  /-- The sampler and its coin count, on the public input `(constants, sketch, L̂)` and the
  normalized records. -/
  S : ((Cst × Sk × ℚ) × List Rec) × List Bool → List ℚ
  coinsS : (Cst × Sk × ℚ) × List Rec → ℕ
  /-- The decoder. -/
  dec : Cst → Sk → ℚ → List ℚ → List ℚ

/-- The intended normalization: the coordinates `z_j 2^{-ℓ₀}` for `j < d` (padding with `0`,
dropping coordinates beyond `d`), replaced by the zero record if one exceeds `Rb` in absolute
value. -/
def normRec (d ℓ₀ : ℕ) (Rb : ℚ) (z : List ℤ) : List ℚ :=
  if (List.ofFn fun j : Fin d => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀).any
      (fun t => decide (Rb < |t|)) then List.replicate d 0
  else List.ofFn fun j : Fin d => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀

namespace Parts

variable {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)

/-- The coarse index from its `q₁ + b₁` coins. -/
def draw₁ (c : Cst) (sk : Sk) (Y : List Rec) (r : List Bool) : ℕ :=
  radiusDraw (C.w₁ c) (ivOf (C.prof₁ c sk Y) (C.thr₁ c) (C.J₁ c) (C.L₁ c)) (C.q₁ c) (C.b₁ c) r

/-- The fine index from its `q₂ + b₂` coins. -/
def draw₂ (c : Cst) (sk : Sk) (j₁ : ℕ) (Y : List Rec) (r : List Bool) : ℕ :=
  radiusDraw (C.w₂ c) (ivOf (C.prof₂ c sk j₁ Y) (C.thr₂ c) (C.J₂ c) (C.L₂ c)) (C.q₂ c) (C.b₂ c) r

/-- Stages 5–6: the sampler on the prefix of length `coinsS` of the remaining coins, then the
decoder. -/
def stage3 (c : Cst) (Y : List Rec) (sk : Sk) (j₁ j₂ : ℕ) (l : List Bool) : List ℚ :=
  C.dec c sk (C.Lhat c j₁ j₂)
    (C.S (((c, sk, C.Lhat c j₁ j₂), Y), l.take (C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y))))

/-- Stage 4: the fine index from the next `q₂ + b₂` coins. -/
def stage2 (c : Cst) (Y : List Rec) (sk : Sk) (j₁ : ℕ) (l : List Bool) : List ℚ :=
  C.stage3 c Y sk j₁ (C.draw₂ c sk j₁ Y (l.take (C.q₂ c + C.b₂ c))) (l.drop (C.q₂ c + C.b₂ c))

/-- Stage 3: the coarse index from the next `q₁ + b₁` coins. -/
def stage1 (c : Cst) (Y : List Rec) (sk : Sk) (l : List Bool) : List ℚ :=
  C.stage2 c Y sk (C.draw₁ c sk Y (l.take (C.q₁ c + C.b₁ c))) (l.drop (C.q₁ c + C.b₁ c))

/-- The algorithm on valid inputs: the sketch from the first `m · d` coins, then the stages. -/
def algCore (c : Cst) (d : ℕ) (Y : List Rec) (l : List Bool) : List ℚ :=
  C.stage1 c Y (C.sketch c (l.take (C.m c * d))) (l.drop (C.m c * d))

end Parts

/-- The record-shape test: every record has length `d`. It is true on every data set
`records X` with `X : Data n d` (`shapeOK_records`), and it bounds `d` by the input length on the
inputs that reach the components. -/
def shapeOK (x : Inst) : Bool := x.2.2.all fun z => z.length == x.1.2.1

theorem shapeOK_records {n d : ℕ} (p : Params) (hd : p.2.1 = d) (ℓ₀ : ℕ) (X : Data n d) :
    shapeOK (p, ℓ₀, records X) = true := by
  simp [shapeOK, records, hd]

/-- **The algorithm.** Inputs that fail the parameter tests or the record-shape test give
`[]`. -/
def alg {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (xr : Inst × List Bool) : List ℚ :=
  if C.valid xr.1.1 xr.1.2.2.length && shapeOK xr.1 then
    C.algCore (C.cst xr.1.1 xr.1.2.1 xr.1.2.2.length) xr.1.1.2.1
      (xr.1.2.2.map (C.norm (C.cst xr.1.1 xr.1.2.1 xr.1.2.2.length))) xr.2
  else []

namespace Parts

variable {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)

/-- The coins read on the path `(sk, j₁, j₂)`. -/
def need (c : Cst) (d : ℕ) (Y : List Rec) (sk : Sk) (j₁ j₂ : ℕ) : ℕ :=
  C.m c * d + ((C.q₁ c + C.b₁ c) + ((C.q₂ c + C.b₂ c) + C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y)))

/-- The coin count `coinsN |x|` covers every path, on every valid input of the right shape. -/
def CoinsEnough (coinsN : ℕ → ℕ) : Prop :=
  ∀ x : Inst, C.valid x.1 x.2.2.length = true → shapeOK x = true → ∀ (sk : Sk) (j₁ j₂ : ℕ),
    C.need (C.cst x.1 x.2.1 x.2.2.length) x.1.2.1
      (x.2.2.map (C.norm (C.cst x.1 x.2.1 x.2.2.length))) sk j₁ j₂ ≤ coinsN (encInst x).length

/-! ### The stage laws -/

/-- The sketch law. -/
def skLaw (c : Cst) (d : ℕ) : PMF Sk := (MaxCut.coins (C.m c * d)).map (C.sketch c)

/-- The coarse radius law. -/
def law₁ (c : Cst) (Y : List Rec) (sk : Sk) : PMF ℕ :=
  radiusLaw (C.w₁ c) (ivOf (C.prof₁ c sk Y) (C.thr₁ c) (C.J₁ c) (C.L₁ c)) (C.q₁ c) (C.b₁ c)

/-- The fine radius law. -/
def law₂ (c : Cst) (Y : List Rec) (sk : Sk) (j₁ : ℕ) : PMF ℕ :=
  radiusLaw (C.w₂ c) (ivOf (C.prof₂ c sk j₁ Y) (C.thr₂ c) (C.J₂ c) (C.L₂ c)) (C.q₂ c) (C.b₂ c)

/-- The sampler law, paired with `L̂`. -/
def law₃ (c : Cst) (Y : List Rec) (sk : Sk) (j₁ j₂ : ℕ) : PMF (ℚ × List ℚ) :=
  (HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y)).map fun θ => (C.Lhat c j₁ j₂, θ)

/-- The decoding post-processing. -/
def decOut (c : Cst) (sk : Sk) (o : ℚ × List ℚ) : List ℚ := C.dec c sk o.1 o.2

end Parts

/-! ### The law as a pipeline -/

theorem lawOf_eq_coins (A : Inst × List Bool → List ℚ) (coinsN : ℕ → ℕ) (x : Inst) :
    lawOf A coinsN x = (MaxCut.coins (coinsN (encInst x).length)).map fun l => A (x, l) := by
  rw [lawOf, MaxCut.coins, PMF.map_comp]
  rfl

/-- Cutting `N ≥ a` coins into the first `a` and the rest. -/
theorem coins_split {β : Type*} {a N : ℕ} (h : a ≤ N) (F : List Bool → List Bool → β) :
    (MaxCut.coins N).map (fun l => F (l.take a) (l.drop a)) =
      (MaxCut.coins a).bind fun r => (MaxCut.coins (N - a)).map (F r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact MaxCut.coins_take_drop a t F

namespace Parts

variable {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)

theorem stage3_law (c : Cst) (Y : List Rec) (sk : Sk) (j₁ j₂ : ℕ) {M : ℕ}
    (hM : C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y) ≤ M) :
    (MaxCut.coins M).map (C.stage3 c Y sk j₁ j₂) = (C.law₃ c Y sk j₁ j₂).map (C.decOut c sk) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
  have e1 : C.stage3 c Y sk j₁ j₂ =
      (fun r => C.dec c sk (C.Lhat c j₁ j₂) (C.S (((c, sk, C.Lhat c j₁ j₂), Y), r))) ∘
        List.take (C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y)) := rfl
  rw [e1, ← PMF.map_comp, MaxCut.coins_map_take, law₃, HKMNScore.lawOf, PMF.map_comp,
    PMF.map_comp, MaxCut.coins, PMF.map_comp]
  rfl

theorem stage2_law (c : Cst) (Y : List Rec) (sk : Sk) (j₁ : ℕ) {M : ℕ}
    (hM : ∀ j₂, (C.q₂ c + C.b₂ c) + C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y) ≤ M) :
    (MaxCut.coins M).map (C.stage2 c Y sk j₁) =
      (C.law₂ c Y sk j₁).bind fun j₂ => (C.law₃ c Y sk j₁ j₂).map (C.decOut c sk) := by
  have hB : C.q₂ c + C.b₂ c ≤ M := le_trans (Nat.le_add_right _ _) (hM 0)
  have e1 : C.stage2 c Y sk j₁ = fun l =>
      (fun r l' => C.stage3 c Y sk j₁ (C.draw₂ c sk j₁ Y r) l')
        (l.take (C.q₂ c + C.b₂ c)) (l.drop (C.q₂ c + C.b₂ c)) := rfl
  rw [e1]
  refine (coins_split hB (fun r l' => C.stage3 c Y sk j₁ (C.draw₂ c sk j₁ Y r) l')).trans ?_
  rw [law₂, radiusLaw, PMF.bind_map]
  congr 1
  funext r
  exact C.stage3_law c Y sk j₁ _ (by have := hM (C.draw₂ c sk j₁ Y r); omega)

theorem stage1_law (c : Cst) (Y : List Rec) (sk : Sk) {M : ℕ}
    (hM : ∀ j₁ j₂, (C.q₁ c + C.b₁ c) + ((C.q₂ c + C.b₂ c) +
      C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y)) ≤ M) :
    (MaxCut.coins M).map (C.stage1 c Y sk) =
      (C.law₁ c Y sk).bind fun j₁ => (C.law₂ c Y sk j₁).bind fun j₂ =>
        (C.law₃ c Y sk j₁ j₂).map (C.decOut c sk) := by
  have hB : C.q₁ c + C.b₁ c ≤ M := le_trans (Nat.le_add_right _ _) (hM 0 0)
  have e1 : C.stage1 c Y sk = fun l =>
      (fun r l' => C.stage2 c Y sk (C.draw₁ c sk Y r) l')
        (l.take (C.q₁ c + C.b₁ c)) (l.drop (C.q₁ c + C.b₁ c)) := rfl
  rw [e1]
  refine (coins_split hB (fun r l' => C.stage2 c Y sk (C.draw₁ c sk Y r) l')).trans ?_
  rw [law₁, radiusLaw, PMF.bind_map]
  congr 1
  funext r
  exact C.stage2_law c Y sk _ fun j₂ => by have := hM (C.draw₁ c sk Y r) j₂; omega

theorem algCore_law (c : Cst) (d : ℕ) (Y : List Rec) {N : ℕ}
    (hN : ∀ sk j₁ j₂, C.need c d Y sk j₁ j₂ ≤ N) :
    (MaxCut.coins N).map (C.algCore c d Y) =
      pipeline (C.skLaw c d) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c) Y := by
  have hA : C.m c * d ≤ N := by
    obtain ⟨sk⟩ : Nonempty Sk := ⟨C.sketch c []⟩
    exact le_trans (Nat.le_add_right _ _) (hN sk 0 0)
  have e1 : C.algCore c d Y = fun l =>
      (fun r l' => C.stage1 c Y (C.sketch c r) l') (l.take (C.m c * d)) (l.drop (C.m c * d)) :=
    rfl
  rw [e1]
  refine (coins_split hA (fun r l' => C.stage1 c Y (C.sketch c r) l')).trans ?_
  rw [pipeline, skLaw, PMF.bind_map]
  congr 1
  funext r
  exact C.stage1_law c Y _ fun j₁ j₂ => by have := hN (C.sketch c r) j₁ j₂; unfold need at this; omega

end Parts

/-- **The law of the algorithm as a pipeline.** On a valid input with enough coins, the output
law is the pipeline of the sketch law, the two radius laws, the sampler law and decoding, at the
normalized records. -/
theorem lawOf_alg {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (x : Inst) (c : Cst)
    (hc : C.cst x.1 x.2.1 x.2.2.length = c) (hv : C.valid x.1 x.2.2.length = true)
    (hs : shapeOK x = true) :
    lawOf (alg C) coinsN x =
      pipeline (C.skLaw c x.1.2.1) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c)
        (x.2.2.map (C.norm c)) := by
  subst hc
  rw [lawOf_eq_coins]
  have e : (fun l => alg C (x, l)) = C.algCore (C.cst x.1 x.2.1 x.2.2.length) x.1.2.1
      (x.2.2.map (C.norm (C.cst x.1 x.2.1 x.2.2.length))) :=
    funext fun l => by simp only [alg, hv, hs, Bool.and_self, ite_true]
  rw [e]
  exact C.algCore_law _ _ _ fun sk j₁ j₂ => hN x hv hs sk j₁ j₂

/-- On invalid parameters the law is the point mass at `[]`. -/
theorem lawOf_alg_invalid {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (x : Inst) (hv : C.valid x.1 x.2.2.length = false) :
    lawOf (alg C) coinsN x = PMF.pure [] := by
  rw [lawOf]
  have e : (fun r : Fin (coinsN (encInst x).length) → Bool => alg C (x, List.ofFn r)) =
      fun _ => [] := funext fun r => by simp [alg, hv]
  rw [e]
  exact PMF.map_const _ _

/-! ### Privacy -/

/-- A constant mechanism is private for every `ε ≥ 0`. -/
theorem dp_const {D ω : Type*} {Adj : D → D → Prop} (o : ω) {ε : ℝ} (hε : 0 ≤ ε) :
    Cslib.Privacy.DifferentiallyPrivate Adj (fun _ => PMF.pure o) ε 0 :=
  Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun _ _ _ _ =>
    le_mul_of_one_le_left (by simp) (ENNReal.one_le_ofReal.2 (Real.one_le_exp hε))

namespace Parts

variable {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)

/-- The normalized records of a data set. -/
def nrec (c : Cst) {n d : ℕ} (X : Data n d) : List Rec := (records X).map (C.norm c)

/-- Neighboring data sets have replace-one neighboring normalized records. -/
theorem nrec_replaceOne (c : Cst) {n d : ℕ} {X X' : Data n d} (h : QNeighbor X X') :
    ReplaceOne (C.nrec c X) (C.nrec c X') := by
  obtain ⟨j, hj⟩ := h
  refine ⟨by simp [nrec, records], j, fun i hi => ?_⟩
  simp only [nrec, records, List.getElem?_map, List.getElem?_ofFn]
  by_cases hin : i < n
  · have hne : (⟨i, hin⟩ : Fin n) ≠ j := fun he => hi (by rw [← he])
    simp [hin, hj _ hne]
  · simp [hin]

/-- **Coarse-stage hypotheses** at the constants `c`: for every sketch, an exact profile `f` with
`RadStage` for `QNeighbor` on `Data n d`, with the approximate values
`X ↦ prof₁ c sk (nrec c X)`. -/
def Coarse (n d : ℕ) (c : Cst) (a τ ζ : ℝ) : Prop :=
  ∀ sk : Sk, ∃ (f : Data n d → ℕ → ℝ) (nb δ γ p₀ : ℝ),
    RadStage (QNeighbor (n := n) (d := d)) (C.J₁ c) (C.L₁ c) (C.thr₁ c) (C.w₁ c) (C.q₁ c)
      (C.b₁ c) (fun X => C.prof₁ c sk (C.nrec c X)) f nb δ γ a τ ζ p₀

/-- **Fine-stage hypotheses**, for every sketch and coarse index. -/
def Fine (n d : ℕ) (c : Cst) (a τ ζ : ℝ) : Prop :=
  ∀ (sk : Sk) (j₁ : ℕ), ∃ (f : Data n d → ℕ → ℝ) (nb δ γ p₀ : ℝ),
    RadStage (QNeighbor (n := n) (d := d)) (C.J₂ c) (C.L₂ c) (C.thr₂ c) (C.w₂ c) (C.q₂ c)
      (C.b₂ c) (fun X => C.prof₂ c sk j₁ (C.nrec c X)) f nb δ γ a τ ζ p₀

/-- **Sampler hypotheses**, for every public input `(c, sk, L̂)`: `SamplerStage` under replace-one
adjacency of the normalized records, with a good set, a score, and a budget `(e, c')` with
`c' + e ≤ cS + ε''`. -/
def Samp (c : Cst) (cS ε'' : ℝ) : Prop :=
  ∀ (sk : Sk) (j₁ j₂ : ℕ), ∃ (good : List ℚ → Prop) (σ : List Rec → List ℚ → ℝ) (e c' : ℝ),
    c' + e ≤ cS + ε'' ∧
      SamplerStage ReplaceOne (fun Y => HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y))
        good σ e c'

end Parts

/-- The radius and sampler stage hypotheses imply privacy for any data-independent sketch law. -/
theorem parts_pipeline_dp {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (n d : ℕ) (c : Cst)
    (P₀ : PMF Sk) {a₁ τ₁ ζ₁ a₂ τ₂ ζ₂ cS ε'' : ℝ}
    (h₁ : C.Coarse n d c a₁ τ₁ ζ₁) (h₂ : C.Fine n d c a₂ τ₂ ζ₂)
    (h₃ : C.Samp c cS ε'') :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (pipeline P₀ (fun X => C.law₁ c (C.nrec c X)) (fun X => C.law₂ c (C.nrec c X))
        (fun X => C.law₃ c (C.nrec c X)) (C.decOut c))
      ((9 * a₁ / 4 + 4 * τ₁ + 2 * ζ₁) + (9 * a₂ / 4 + 4 * τ₂ + 2 * ζ₂) + (2 * cS + 2 * ε'')) 0 := by
  refine pipeline_dp ?_ ?_ ?_
  · intro X X' hX sk j
    obtain ⟨f, nb, δ, γ, p₀, hS⟩ := h₁ sk
    exact Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.1 hS.dp hX j
  · intro X X' hX sk j₁ j
    obtain ⟨f, nb, δ, γ, p₀, hS⟩ := h₂ sk j₁
    exact Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.1 hS.dp hX j
  · intro X X' hX sk j₁ j₂ o
    obtain ⟨good, σ, e', c', hle, hS⟩ := h₃ sk j₁ j₂
    have hr := MaxCut.map_apply_le (fun θ => hS.ratio (C.nrec_replaceOne c hX) θ)
      (fun θ => (C.Lhat c j₁ j₂, θ)) o
    refine hr.trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- **Privacy of the algorithm on valid parameters.** For every valid parameter tuple, every `n`
and every `ℓ₀`, under the coarse, fine and sampler hypotheses at the constants
`c = C.cst p ℓ₀ n`, the algorithm is pure `ε_tot`-differentially private under `QNeighbor`, with
`ε_tot = (9a₁/4 + 4τ₁ + 2ζ₁) + (9a₂/4 + 4τ₂ + 2ζ₂) + (2cS + 2ε'')`. -/
theorem alg_dp {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (k d : ℕ) (R ε α β : ℚ) (n ℓ₀ : ℕ)
    (hv : C.valid (k, d, R, ε, α, β) n = true) {a₁ τ₁ ζ₁ a₂ τ₂ ζ₂ cS ε'' : ℝ}
    (h₁ : C.Coarse n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₁ τ₁ ζ₁)
    (h₂ : C.Fine n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₂ τ₂ ζ₂)
    (h₃ : C.Samp (C.cst (k, d, R, ε, α, β) ℓ₀ n) cS ε'') :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => lawOf (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X))
      ((9 * a₁ / 4 + 4 * τ₁ + 2 * ζ₁) + (9 * a₂ / 4 + 4 * τ₂ + 2 * ζ₂) + (2 * cS + 2 * ε'')) 0 := by
  set c := C.cst (k, d, R, ε, α, β) ℓ₀ n with hc
  have e : (fun X : Data n d => lawOf (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X)) =
      pipeline (C.skLaw c d) (fun X => C.law₁ c (C.nrec c X)) (fun X => C.law₂ c (C.nrec c X))
        (fun X => C.law₃ c (C.nrec c X)) (C.decOut c) := by
    funext X
    have hlen : (records X).length = n := by simp [records]
    rw [lawOf_alg C coinsN hN _ c (by simp only [hlen]; exact hc.symm)
      (by simp only [hlen]; exact hv) (shapeOK_records (k, d, R, ε, α, β) rfl ℓ₀ X)]
    rfl
  rw [e]
  exact parts_pipeline_dp C n d c _ h₁ h₂ h₃

/-- **Privacy on invalid parameters**: the law is constant, private for every `ε ≥ 0`. -/
theorem alg_dp_invalid {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ) (k d : ℕ)
    (R ε α β : ℚ) (n ℓ₀ : ℕ) (hv : C.valid (k, d, R, ε, α, β) n = false) {ε' : ℝ}
    (hε' : 0 ≤ ε') :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => lawOf (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X)) ε' 0 := by
  have e : (fun X : Data n d => lawOf (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X)) =
      fun _ => PMF.pure [] :=
    funext fun X => lawOf_alg_invalid C coinsN _ (by simpa [records] using hv)
  rw [e]
  exact dp_const _ hε'

/-- **Privacy for every parameter tuple**, at any `ε' ≥ max(0, ε_tot)`: the hypotheses are needed
only when the parameters are valid. -/
theorem alg_dp_le {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (k d : ℕ) (R ε α β : ℚ) (n ℓ₀ : ℕ)
    {a₁ τ₁ ζ₁ a₂ τ₂ ζ₂ cS ε'' ε' : ℝ}
    (hyp : C.valid (k, d, R, ε, α, β) n = true →
      C.Coarse n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₁ τ₁ ζ₁ ∧
        C.Fine n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₂ τ₂ ζ₂ ∧
          C.Samp (C.cst (k, d, R, ε, α, β) ℓ₀ n) cS ε'')
    (hle : (9 * a₁ / 4 + 4 * τ₁ + 2 * ζ₁) + (9 * a₂ / 4 + 4 * τ₂ + 2 * ζ₂) +
      (2 * cS + 2 * ε'') ≤ ε') (hε' : 0 ≤ ε') :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => lawOf (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X)) ε' 0 := by
  cases hv : C.valid (k, d, R, ε, α, β) n
  · exact alg_dp_invalid C coinsN k d R ε α β n ℓ₀ hv hε'
  · obtain ⟨h₁, h₂, h₃⟩ := hyp hv
    exact (alg_dp C coinsN hN k d R ε α β n ℓ₀ hv h₁ h₂ h₃).mono hle le_rfl

/-! ### The budget -/

/-- With `a = ε/18`, `τ = ε/32`, `ζ = ε/64` in both radius stages, `ε'' = ε/(8(Cp + 1))` and
`c = Cp ε''`, the total is `13ε/16`. -/
theorem budget_eq (ε Cp : ℝ) (hCp : 0 ≤ Cp) :
    (9 * (ε / 18) / 4 + 4 * (ε / 32) + 2 * (ε / 64)) +
        (9 * (ε / 18) / 4 + 4 * (ε / 32) + 2 * (ε / 64)) +
        (2 * (Cp * (ε / (8 * (Cp + 1)))) + 2 * (ε / (8 * (Cp + 1)))) = 13 * ε / 16 := by
  have h : Cp + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The budget is at most `ε`.** -/
theorem budget_le {ε Cp : ℝ} (hε : 0 ≤ ε) (hCp : 0 ≤ Cp) :
    (9 * (ε / 18) / 4 + 4 * (ε / 32) + 2 * (ε / 64)) +
        (9 * (ε / 18) / 4 + 4 * (ε / 32) + 2 * (ε / 64)) +
        (2 * (Cp * (ε / (8 * (Cp + 1)))) + 2 * (ε / (8 * (Cp + 1)))) ≤ ε := by
  rw [budget_eq ε Cp hCp]
  linarith

end SparseMean.Assembly
