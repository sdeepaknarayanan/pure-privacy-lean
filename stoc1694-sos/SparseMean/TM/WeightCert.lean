import SparseMean.TM.ConstCert
import SparseMean.Assembly.RadiusRational

/-!
# Polynomial-time certificates for the radius stage's rational data (`TM_PLAN.md`, item C2)

The rational level weights, the level-probability floor, the bit counts and the grid step of
`SparseMean/Assembly/RadiusRational.lean`.

## The cap

`expNegQ x T = 1 / S^m` raises the Taylor sum `S` to the power `m = redQ x = ⌈x⌉₊ + 1`, which is
exponential in the bit length of `x`. So the certificates are for capped versions, in MaxCut's
style (`MaxCut/TM/ParamsCert.lean`, `stepsC`): the exponent is `redC P x = min P (redQ x)` for a
unary cap `P`, and the capped functions agree with the paper's when the cap is large enough:

* `levelWeightApproxC_eq`: `levelWeightApproxC P a τ L l = levelWeightApprox a τ L l` when
  `levelK a L ≤ P` (for every `l ≤ L`);
* `levelWeightsC_eq`: the list of the `L + 1` weights;
* `p₀QC_eq`: `p₀QC P a τ L N = p₀Q a τ L N` when `levelK a L ≤ P` and `redQ (2τ) ≤ P`;
* `levelK_le_of_le_eight`: `levelK a L ≤ L + 4` for `a ≤ 8`, so for the algorithm's
  `a = ε/18 ≤ 1` the cap `P = L + 4` (in unary, as the number of levels) suffices.

## Certificates

* `taylorQ_polyTime` (`T` in unary), `sQ_polyTime`, `redC_polyTime`, `expNegQC_polyTime`,
  `oneSubExpNegQC_polyTime`, `levelK_polyTime`, `levelTerms_polyTime`;
* `levelWeightApproxC_polyTime`, `levelWeightsC_polyTime` (with `L` in unary);
* `rhoQ_polyTime`, `expNegLoQC_polyTime`, `oneSubLoQC_polyTime`, `p₀QC_polyTime`;
* `bitsForQ_polyTime`, `levelBitsQ_polyTime`, `indexBitsQ_polyTime` (outputs in unary);
* `stepQ_polyTime`, `coarseGridQ_polyTime`, `fineGridQ_polyTime`.

`taylorQ` is a `Finset` sum; `taylorQ_eq_list` rewrites it as a list sum.
-/

open Turing.MultiTapeTM SparseMean.Bit

namespace SparseMean.TM

attribute [local fun_prop] MaxCut.TM.ratSum_polyTime' MaxCut.TM.natCeil_polyTime'

/-! ### The Taylor sum -/

/-- `taylorQ` as a list sum. -/
theorem taylorQ_eq_list (y : ℚ) (T : ℕ) :
    taylorQ y T = ((List.range T).map fun i : ℕ ↦ y ^ i / (i.factorial : ℚ)).sum := by
  rw [list_sum_map_range_rat]; rfl

theorem factorialQ_polyTime : ComputableInPolyTime (fun i : ℕ ↦ (i.factorial : ℚ)) encUnary encRat :=
  ComputableInPolyTime.rat_natCast.comp ComputableInPolyTime.binary_factorial

@[fun_prop]
theorem factorialQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ ((f a).factorial : ℚ)) input encRat := by
  have hc := factorialQ_polyTime.comp hf
  exact hc

/-- **The Taylor sum `∑_{i < T} yⁱ/i!`**, with `T` in unary. -/
theorem taylorQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ taylorQ p.1 p.2) (encPair encRat encUnary) encRat := by
  have e : (fun p : ℚ × ℕ ↦ taylorQ p.1 p.2) =
      fun p ↦ ((List.range p.2).map fun i : ℕ ↦ p.1 ^ i / (i.factorial : ℚ)).sum :=
    funext fun p ↦ taylorQ_eq_list p.1 p.2
  rw [e]
  polytime

@[fun_prop]
theorem taylorQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ taylorQ (f a) (g a)) input encRat := by
  have hc := taylorQ_polyTime.comp (hf.prod hg)
  exact hc

theorem redQ_polyTime : ComputableInPolyTime redQ encRat encNat := by
  unfold redQ
  polytime

@[fun_prop]
theorem redQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ redQ (f a)) input encNat := redQ_polyTime.comp hf

theorem sQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ sQ p.1 p.2) (encPair encRat encUnary) encRat := by
  unfold sQ
  polytime

@[fun_prop]
theorem sQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ sQ (f a) (g a)) input encRat := by
  have hc := sQ_polyTime.comp (hf.prod hg)
  exact hc

/-! ### Capped exponents -/

/-- The number of reduction factors, capped at `P`. -/
def redC (P : ℕ) (x : ℚ) : ℕ := min P (redQ x)

theorem redC_eq {P : ℕ} {x : ℚ} (h : redQ x ≤ P) : redC P x = redQ x := min_eq_right h

/-- `redC` in unary (it is at most the unary cap). -/
theorem redC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ ↦ redC p.1 p.2) (encPair encUnary encRat) encUnary := by
  unfold redC
  exact ComputableInPolyTime.binary_min_unary' (by polytime) (redQ_polyTime' (by polytime))

@[fun_prop]
theorem redC_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ redC (f a) (g a)) input encUnary := redC_polyTime.comp (hf.prod hg)

/-- `expNegQ` with the capped exponent. -/
def expNegQC (P : ℕ) (x : ℚ) (T : ℕ) : ℚ := 1 / sQ x T ^ redC P x

/-- `oneSubExpNegQ` with the capped exponent. -/
def oneSubExpNegQC (P : ℕ) (u : ℚ) (T : ℕ) : ℚ := 1 - expNegQC P u T

/-- The level weights with the capped exponents. -/
def levelWeightQC (P : ℕ) (a : ℚ) (L T l : ℕ) : ℚ :=
  if l < L then expNegQC P (a * l / 8) T * oneSubExpNegQC P (a / 8) T else expNegQC P (a * L / 8) T

/-- **The capped rational level weights.** -/
def levelWeightApproxC (P : ℕ) (a τ : ℚ) (L l : ℕ) : ℚ := levelWeightQC P a L (levelTerms a τ L) l

/-- The list of the `L + 1` capped level weights. -/
def levelWeightsC (P : ℕ) (a τ : ℚ) (L : ℕ) : List ℚ :=
  (List.range (L + 1)).map (levelWeightApproxC P a τ L)

theorem expNegQC_eq {P : ℕ} {x : ℚ} (T : ℕ) (h : redQ x ≤ P) : expNegQC P x T = expNegQ x T := by
  unfold expNegQC expNegQ; rw [redC_eq h]

theorem oneSubExpNegQC_eq {P : ℕ} {u : ℚ} (T : ℕ) (h : redQ u ≤ P) :
    oneSubExpNegQC P u T = oneSubExpNegQ u T := by
  unfold oneSubExpNegQC oneSubExpNegQ; rw [expNegQC_eq T h]

theorem natCeil_mul_div_le (a : ℚ) {l L : ℕ} (hl : l ≤ L) : ⌈a * l / 8⌉₊ ≤ ⌈a * L / 8⌉₊ := by
  rcases le_or_gt 0 a with ha | ha
  · apply Nat.ceil_mono
    have : (l : ℚ) ≤ L := by exact_mod_cast hl
    have : a * l ≤ a * L := mul_le_mul_of_nonneg_left this ha
    linarith
  · have : a * l / 8 ≤ 0 := by
      have : (0 : ℚ) ≤ l := by positivity
      have : a * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le this
      linarith
    rw [Nat.ceil_eq_zero.2 this]; exact Nat.zero_le _

theorem redQ_le_levelK (a : ℚ) {l L : ℕ} (hl : l ≤ L) : redQ (a * l / 8) ≤ levelK a L := by
  unfold redQ levelK; have := natCeil_mul_div_le a hl; omega

theorem redQ_div_le_levelK (a : ℚ) (L : ℕ) : redQ (a / 8) ≤ levelK a L := by
  unfold redQ levelK; omega

/-- **The capped weights are the paper's weights** when `levelK a L ≤ P`. -/
theorem levelWeightApproxC_eq {P : ℕ} {a : ℚ} (τ : ℚ) {L : ℕ} (hP : levelK a L ≤ P) (l : ℕ) :
    levelWeightApproxC P a τ L l = levelWeightApprox a τ L l := by
  unfold levelWeightApproxC levelWeightApprox levelWeightQC levelWeightQ
  split_ifs with hl
  · rw [expNegQC_eq _ ((redQ_le_levelK a hl.le).trans hP),
      oneSubExpNegQC_eq _ ((redQ_div_le_levelK a L).trans hP)]
  · rw [expNegQC_eq _ ((redQ_le_levelK a le_rfl).trans hP)]

theorem levelWeightsC_eq {P : ℕ} {a : ℚ} (τ : ℚ) {L : ℕ} (hP : levelK a L ≤ P) :
    levelWeightsC P a τ L = List.ofFn fun l : Fin (L + 1) ↦ levelWeightApprox a τ L l := by
  unfold levelWeightsC
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, levelWeightApproxC_eq τ hP]

/-- For `a ≤ 8` the cap `L + 4` suffices. -/
theorem levelK_le_of_le_eight {a : ℚ} (ha : a ≤ 8) (L : ℕ) : levelK a L ≤ L + 4 := by
  unfold levelK
  have h1 : ⌈a * L / 8⌉₊ ≤ L := by
    apply Nat.ceil_le.2
    have : (0 : ℚ) ≤ L := by positivity
    have : a * L ≤ 8 * L := mul_le_mul_of_nonneg_right ha this
    linarith
  have h2 : ⌈a / 8⌉₊ ≤ 1 := by
    apply Nat.ceil_le.2; push_cast; linarith
  omega

/-! ### Certificates of the weights -/

theorem expNegQC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℕ ↦ expNegQC p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat encUnary)) encRat := by
  unfold expNegQC
  polytime

@[fun_prop]
theorem expNegQC_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ expNegQC (f a) (g a) (h a)) input encRat := by
  have hc := expNegQC_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

theorem oneSubExpNegQC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℕ ↦ oneSubExpNegQC p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat encUnary)) encRat := by
  unfold oneSubExpNegQC
  polytime

@[fun_prop]
theorem oneSubExpNegQC_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ oneSubExpNegQC (f a) (g a) (h a)) input encRat := by
  have hc := oneSubExpNegQC_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

theorem levelK_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ levelK p.1 p.2) (encPair encRat encNat) encNat := by
  unfold levelK
  polytime

@[fun_prop]
theorem levelK_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a ↦ levelK (f a) (g a)) input encNat := by
  have hc := levelK_polyTime.comp (hf.prod hg)
  exact hc

/-- The number of Taylor terms, in unary. -/
theorem levelTerms_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℕ ↦ levelTerms p.1 p.2.1 p.2.2)
      (encPair encRat (encPair encRat encNat)) encUnary := by
  unfold levelTerms
  have h : ComputableInPolyTime (fun p : ℚ × ℚ × ℕ ↦ ⌈(levelK p.1 p.2.2 : ℚ) / p.2.1⌉₊)
      (encPair encRat (encPair encRat encNat)) encNat := by polytime
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_clog_two.comp h)
    (ComputableInPolyTime.const 2)

@[fun_prop]
theorem levelTerms_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encNat) :
    ComputableInPolyTime (fun a ↦ levelTerms (f a) (g a) (h a)) input encUnary := by
  have hc := levelTerms_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

/-- The arguments `(P, a, τ, L, l)`: the cap in unary, `L` and `l` in binary. -/
abbrev encWArgs : ℕ × ℚ × ℚ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encRat (encPair encRat (encPair encNat encNat)))

/-- **The capped rational level weight.** -/
theorem levelWeightApproxC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦
      levelWeightApproxC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encWArgs encRat := by
  have hT : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ levelTerms p.2.1 p.2.2.1 p.2.2.2.1)
      encWArgs encUnary := levelTerms_polyTime' (by polytime) (by polytime) (by polytime)
  have hP : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.1) encWArgs encUnary := by polytime
  have h1 := expNegQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.1 * (p.2.2.2.2 : ℚ) / 8)
      encWArgs encRat) hT
  have h2 := oneSubExpNegQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.1 / 8) encWArgs encRat) hT
  have h3 := expNegQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.1 * (p.2.2.2.1 : ℚ) / 8)
      encWArgs encRat) hT
  have hc : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ decide (p.2.2.2.2 < p.2.2.2.1))
      encWArgs encBool :=
    ComputableInPolyTime.binary_lt'
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.2.2.2) encWArgs encNat)
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.2.2.1) encWArgs encNat)
  have hfin := hc.ite' (ComputableInPolyTime.rat_mul' h1 h2) h3
  have e : (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ levelWeightApproxC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
      fun p ↦ if decide (p.2.2.2.2 < p.2.2.2.1) = true then
        expNegQC p.1 (p.2.1 * (p.2.2.2.2 : ℚ) / 8) (levelTerms p.2.1 p.2.2.1 p.2.2.2.1) *
          oneSubExpNegQC p.1 (p.2.1 / 8) (levelTerms p.2.1 p.2.2.1 p.2.2.2.1)
        else expNegQC p.1 (p.2.1 * (p.2.2.2.1 : ℚ) / 8) (levelTerms p.2.1 p.2.2.1 p.2.2.2.1) := by
    funext p
    unfold levelWeightApproxC levelWeightQC
    simp only [decide_eq_true_eq]
  rw [e]
  exact hfin

@[fun_prop]
theorem levelWeightApproxC_polyTime' {α : Type} {input : α ↪ List Bool} {f₁ f₄ f₅ : α → ℕ}
    {f₂ f₃ : α → ℚ} (h₁ : ComputableInPolyTime f₁ input encUnary)
    (h₂ : ComputableInPolyTime f₂ input encRat) (h₃ : ComputableInPolyTime f₃ input encRat)
    (h₄ : ComputableInPolyTime f₄ input encNat) (h₅ : ComputableInPolyTime f₅ input encNat) :
    ComputableInPolyTime (fun a ↦ levelWeightApproxC (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a)) input
      encRat := by
  have hc := levelWeightApproxC_polyTime.comp (h₁.prod (h₂.prod (h₃.prod (h₄.prod h₅))))
  exact hc

/-- **The list of the `L + 1` capped level weights**, with `P` and `L` in unary. -/
theorem levelWeightsC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ ↦ levelWeightsC p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encRat (encPair encRat encUnary))) (encList encRat) := by
  unfold levelWeightsC
  have hw : ComputableInPolyTime
      (fun q : (ℕ × ℚ × ℚ × ℕ) × ℕ ↦ levelWeightApproxC q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encUnary (encPair encRat (encPair encRat encUnary))) encUnary) encRat :=
    levelWeightApproxC_polyTime' (by polytime) (by polytime) (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime

/-! ### The level-probability floor -/

/-- `expNegLoQ` with the capped exponent. -/
def expNegLoQC (P : ℕ) (x : ℚ) (T : ℕ) : ℚ :=
  1 / ((1 + rhoQ T) ^ redC P x * sQ x T ^ redC P x)

/-- `oneSubLoQ` with the capped exponent. -/
def oneSubLoQC (P : ℕ) (u : ℚ) (T : ℕ) : ℚ := oneSubExpNegQC P u T / (1 + rhoQ T) ^ redC P u

/-- **The capped floor.** -/
def p₀QC (P : ℕ) (a τ : ℚ) (L N : ℕ) : ℚ :=
  expNegLoQC P (2 * τ) (levelTerms a τ L) * oneSubLoQC P (a / 8) (levelTerms a τ L) *
    expNegLoQC P (a * L / 8) (levelTerms a τ L) / N

theorem expNegLoQC_eq {P : ℕ} {x : ℚ} (T : ℕ) (h : redQ x ≤ P) :
    expNegLoQC P x T = expNegLoQ x T := by
  unfold expNegLoQC expNegLoQ; rw [redC_eq h]

theorem oneSubLoQC_eq {P : ℕ} {u : ℚ} (T : ℕ) (h : redQ u ≤ P) :
    oneSubLoQC P u T = oneSubLoQ u T := by
  unfold oneSubLoQC oneSubLoQ; rw [redC_eq h, oneSubExpNegQC_eq T h]

/-- **The capped floor is the paper's** when `levelK a L ≤ P` and `redQ (2τ) ≤ P`. -/
theorem p₀QC_eq {P : ℕ} {a τ : ℚ} {L : ℕ} (N : ℕ) (hP : levelK a L ≤ P) (hτ : redQ (2 * τ) ≤ P) :
    p₀QC P a τ L N = p₀Q a τ L N := by
  unfold p₀QC p₀Q
  rw [expNegLoQC_eq _ hτ, oneSubLoQC_eq _ ((redQ_div_le_levelK a L).trans hP),
    expNegLoQC_eq _ ((redQ_le_levelK a le_rfl).trans hP)]

theorem rhoQ_polyTime : ComputableInPolyTime rhoQ encUnary encRat := by
  unfold rhoQ
  polytime

@[fun_prop]
theorem rhoQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ rhoQ (f a)) input encRat := by
  have hc := rhoQ_polyTime.comp hf
  exact hc

theorem expNegLoQC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℕ ↦ expNegLoQC p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat encUnary)) encRat := by
  unfold expNegLoQC
  polytime

@[fun_prop]
theorem expNegLoQC_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ expNegLoQC (f a) (g a) (h a)) input encRat := by
  have hc := expNegLoQC_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

theorem oneSubLoQC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℕ ↦ oneSubLoQC p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat encUnary)) encRat := by
  unfold oneSubLoQC
  polytime

@[fun_prop]
theorem oneSubLoQC_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ oneSubLoQC (f a) (g a) (h a)) input encRat := by
  have hc := oneSubLoQC_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

/-- **The capped floor**, as a function of `(P, a, τ, L, N)` (`P` in unary). -/
theorem p₀QC_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p₀QC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encWArgs encRat := by
  unfold p₀QC
  have hT : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ levelTerms p.2.1 p.2.2.1 p.2.2.2.1)
      encWArgs encUnary := levelTerms_polyTime' (by polytime) (by polytime) (by polytime)
  have hP : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.1) encWArgs encUnary := by polytime
  have h1 := expNegLoQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ 2 * p.2.2.1) encWArgs encRat) hT
  have h2 := oneSubLoQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.1 / 8) encWArgs encRat) hT
  have h3 := expNegLoQC_polyTime' hP
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ p.2.1 * (p.2.2.2.1 : ℚ) / 8)
      encWArgs encRat) hT
  have hN : ComputableInPolyTime (fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦ (p.2.2.2.2 : ℚ)) encWArgs encRat := by
    polytime
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' h1 h2) h3) hN

/-! ### Bit counts -/

/-- `⌈log₂ ⌈A/c⌉⌉`, in unary. -/
theorem bitsForQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ bitsForQ p.1 p.2) (encPair encRat encRat) encUnary := by
  unfold bitsForQ
  exact ComputableInPolyTime.binary_clog_two.comp (by polytime)

@[fun_prop]
theorem bitsForQ_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ bitsForQ (f a) (g a)) input encUnary := by
  have hc := bitsForQ_polyTime.comp (hf.prod hg)
  exact hc

/-- **The level bits**, as a function of `(L, p₀, ζ)`. -/
theorem levelBitsQ_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ℚ ↦ levelBitsQ p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encRat encRat)) encUnary := by
  unfold levelBitsQ
  polytime

@[fun_prop]
theorem levelBitsQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g h : α → ℚ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encRat) :
    ComputableInPolyTime (fun a ↦ levelBitsQ (f a) (g a) (h a)) input encUnary := by
  have hc := levelBitsQ_polyTime.comp (hf.prod (hg.prod hh))
  exact hc

/-- **The index bits**, as a function of `(N, ζ)`. -/
theorem indexBitsQ_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ ↦ indexBitsQ p.1 p.2) (encPair encNat encRat) encUnary := by
  unfold indexBitsQ
  polytime

@[fun_prop]
theorem indexBitsQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ indexBitsQ (f a) (g a)) input encUnary := by
  have hc := indexBitsQ_polyTime.comp (hf.prod hg)
  exact hc

/-! ### The grid -/

/-- **The step `⌊√k⌋ + 1`.** -/
theorem stepQ_polyTime : ComputableInPolyTime SparseMean.stepQ encNat encRat := by
  unfold SparseMean.stepQ
  polytime

@[fun_prop]
theorem stepQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a ↦ SparseMean.stepQ (f a)) input encRat := by
  have hc := stepQ_polyTime.comp hf
  exact hc

theorem coarseGridQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ SparseMean.coarseGridQ p.1 p.2) (encPair encRat encNat)
      encRat := by
  unfold SparseMean.coarseGridQ
  polytime

theorem fineGridQ_polyTime :
    ComputableInPolyTime (fun p : (ℚ × ℚ × ℚ) × ℕ ↦ SparseMean.fineGridQ p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encRat (encPair encRat encRat)) encNat) encRat := by
  unfold SparseMean.fineGridQ
  simp only [max_def]
  polytime

end SparseMean.TM
