import SparseMean.Assembly.AlgPrivacy

/-!
# The union bound over the pipeline of `alg` (`ASSEMBLY_PLAN.md`, utility events and budgets)

On a valid input with enough coins, `lawOf (alg C) coinsN x` is the `pipeline` of the sketch law,
the two radius laws, the sampler law and decoding (`lawOf_alg`). The failure probability of the
whole algorithm is at most the sum of the stage failure probabilities:
* `p_sk`, the sketch-law mass outside a good set `Gsk` of sketches;
* `p_rad`, for every good sketch, the mass of radii `L̂` in a bad set `Brad sk` (the form of
  `Parts.radius_bad_le`);
* `p_samp`, for every good sketch and every radius `L̂ ∉ Brad sk`, the mass of sampler outputs
  that the decoder sends into the bad set (the form of `sampler_decode_utility`).

## Main results

* `pipeline_bad_le`: the union bound for an abstract four-stage `pipeline`, from
  `MaxCut.bind_toOuterMeasure_le` applied twice (to the sketch, then to the pair of radius
  indices).
* `alg_bad_le`: the same for `lawOf (alg C) coinsN x`, with the decoding stage written as the
  sampler law `HKMNScore.lawOf C.S C.coinsS` pushed through `C.dec`.
* `outBad_sub`: the frozen bad event `α² < ∑ (outVec d y j - μ⋆ j)²` of `Bit.Theorem10_1` lies in
  `¬ ‖v - μ⋆‖ ≤ α` for any `v : Vec d` with the coordinates `outVec d y`.
* `alg_outBad_le`: `alg_bad_le` at the frozen bad event, with the sampler hypothesis in the form
  of `sampler_decode_utility` (a decoder vector `decV` that agrees with `outVec` of `C.dec`).
* `alg_outBad_le_half`: with `p_sk = β/8`, `p_rad ≤ β/8`, `p_samp ≤ β/8`, the failure
  probability is at most `3β/8 ≤ β/2`.
* `signsOf`, `coins_map_signsOf`, `skLaw_compl_eq_signProb`: if the sketch is a function of the
  sign pattern `signsOf m d l` read from the `m·d` coins `l`, the sketch-law mass of a set of
  sketches is `signProb` of its preimage (the uniform law of the signs, as in `SparseRIP`).
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit

/-! ### The abstract union bound -/

section Abstract

variable {D α β γ δ ω ρ : Type*}

/-- Two binds as one bind over the pair. -/
theorem bind_bind_eq_pair (P₁ : PMF β) (P₂ : β → PMF γ) (Q : β → γ → PMF δ) :
    P₁.bind (fun a => (P₂ a).bind (Q a)) =
      (P₁.bind fun a => (P₂ a).map (Prod.mk a)).bind fun ab => Q ab.1 ab.2 := by
  rw [PMF.bind_bind]
  congr 1
  funext a
  rw [PMF.bind_map]
  rfl

/-- The pair law pushed through `L` is the radius law `P₁.bind (P₂ · |>.map (L ·))`. -/
theorem pair_toOuterMeasure_preimage (P₁ : PMF β) (P₂ : β → PMF γ) (L : β → γ → ρ)
    (B : Set ρ) :
    (P₁.bind fun a => (P₂ a).map (Prod.mk a)).toOuterMeasure {ab | L ab.1 ab.2 ∈ B} =
      (P₁.bind fun a => (P₂ a).map (L a)).toOuterMeasure B := by
  have e : (P₁.bind fun a => (P₂ a).map (L a)) =
      (P₁.bind fun a => (P₂ a).map (Prod.mk a)).map fun ab => L ab.1 ab.2 := by
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  rw [e, PMF.toOuterMeasure_map_apply]
  rfl

/-- **The union bound over a four-stage pipeline.** The sketch `s ~ P₀` lies outside `Gsk` with
mass at most `p_sk`; for `s ∈ Gsk` the radius `L a b` of the two middle stages lies in `Brad s`
with mass at most `p_rad`; for `s ∈ Gsk` and `L a b ∉ Brad s` the last stage lands in `Bad` with
mass at most `p_samp`. Then the pipeline lands in `Bad` with mass at most
`p_sk + p_rad + p_samp`. -/
theorem pipeline_bad_le (P₀ : PMF α) (P₁ : D → α → PMF β) (P₂ : D → α → β → PMF γ)
    (P₃ : D → α → β → γ → PMF δ) (f : α → δ → ω) (X : D) (L : β → γ → ρ) (Gsk : Set α)
    (Brad : α → Set ρ) (Bad : Set ω) {p_sk p_rad p_samp : ℝ≥0∞}
    (hsk : P₀.toOuterMeasure Gskᶜ ≤ p_sk)
    (hrad : ∀ s ∈ Gsk,
      ((P₁ X s).bind fun a => (P₂ X s a).map (L a)).toOuterMeasure (Brad s) ≤ p_rad)
    (hsamp : ∀ s ∈ Gsk, ∀ a b, L a b ∉ Brad s →
      ((P₃ X s a b).map (f s)).toOuterMeasure Bad ≤ p_samp) :
    (pipeline P₀ P₁ P₂ P₃ f X).toOuterMeasure Bad ≤ p_sk + p_rad + p_samp := by
  unfold pipeline
  refine (MaxCut.bind_toOuterMeasure_le P₀ _ Gskᶜ Bad (c := p_rad + p_samp) ?_).trans ?_
  · intro s hs
    have hs' : s ∈ Gsk := by simpa using hs
    rw [bind_bind_eq_pair (P₁ X s) (P₂ X s) fun a b => (P₃ X s a b).map (f s)]
    have hK : ∀ ab ∉ {ab : β × γ | L ab.1 ab.2 ∈ Brad s},
        ((P₃ X s ab.1 ab.2).map (f s)).toOuterMeasure Bad ≤ p_samp :=
      fun ab hab => hsamp s hs' ab.1 ab.2 hab
    refine (MaxCut.bind_toOuterMeasure_le ((P₁ X s).bind fun a => (P₂ X s a).map (Prod.mk a))
      (fun ab => (P₃ X s ab.1 ab.2).map (f s)) {ab | L ab.1 ab.2 ∈ Brad s} Bad hK).trans ?_
    rw [pair_toOuterMeasure_preimage]
    exact add_le_add (hrad s hs') le_rfl
  · rw [add_assoc]
    exact add_le_add hsk le_rfl

end Abstract

/-! ### The union bound for `alg` -/

/-- The decoding stage of `alg`: `law₃` followed by `decOut` is the sampler law pushed through
the decoder. -/
theorem Parts.law₃_map_decOut {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (c : Cst)
    (Y : List Rec) (sk : Sk) (j₁ j₂ : ℕ) :
    (C.law₃ c Y sk j₁ j₂).map (C.decOut c sk) =
      (HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y)).map
        (C.dec c sk (C.Lhat c j₁ j₂)) := by
  rw [Parts.law₃, PMF.map_comp]
  rfl

/-- **The union bound for `alg`.** On a valid input `x` with enough coins, at the constants `c`
and the normalized records `Y = x.2.2.map (C.norm c)`: if the sketch law puts mass at most `p_sk`
outside `Gsk`; for every `sk ∈ Gsk` the two radius stages give `L̂ ∈ Brad sk` with mass at most
`p_rad`; and for every `sk ∈ Gsk` and every `L̂ = C.Lhat c j₁ j₂ ∉ Brad sk` the sampler output
`θ` has `C.dec c sk L̂ θ ∈ Bad` with mass at most `p_samp`; then the output lands in `Bad` with
mass at most `p_sk + p_rad + p_samp`. -/
theorem alg_bad_le {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (x : Inst) (c : Cst)
    (hc : C.cst x.1 x.2.1 x.2.2.length = c) (hv : C.valid x.1 x.2.2.length = true)
    (hs : shapeOK x = true)
    (Gsk : Set Sk) (Brad : Sk → Set ℚ) (Bad : Set (List ℚ)) {p_sk p_rad p_samp : ℝ≥0∞}
    (hsk : (C.skLaw c x.1.2.1).toOuterMeasure Gskᶜ ≤ p_sk)
    (hrad : ∀ sk ∈ Gsk, ((C.law₁ c (x.2.2.map (C.norm c)) sk).bind fun j₁ =>
        (C.law₂ c (x.2.2.map (C.norm c)) sk j₁).map (C.Lhat c j₁)).toOuterMeasure (Brad sk) ≤
      p_rad)
    (hsamp : ∀ sk ∈ Gsk, ∀ j₁ j₂, C.Lhat c j₁ j₂ ∉ Brad sk →
      (HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂), x.2.2.map (C.norm c))).toOuterMeasure
        {θ | C.dec c sk (C.Lhat c j₁ j₂) θ ∈ Bad} ≤ p_samp) :
    (lawOf (alg C) coinsN x).toOuterMeasure Bad ≤ p_sk + p_rad + p_samp := by
  rw [lawOf_alg C coinsN hN x c hc hv hs]
  refine pipeline_bad_le _ _ _ _ _ _ (C.Lhat c) Gsk Brad Bad hsk hrad ?_
  intro sk hsk' j₁ j₂ hL
  rw [Parts.law₃_map_decOut, PMF.toOuterMeasure_map_apply]
  exact hsamp sk hsk' j₁ j₂ hL

/-! ### The frozen bad event -/

/-- The frozen bad event `α² < ∑ (outVec d y j - μ⋆ j)²` forces `‖v - μ⋆‖ > α` for a vector `v`
with the coordinates `outVec d y`. -/
theorem outBad_sub {d : ℕ} (μs : Vec d) (α : ℝ) (y : List ℚ) (v : Vec d)
    (hv : ∀ j, v j = outVec d y j) (hy : α ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2) :
    ¬ ‖v - μs‖ ≤ α := by
  intro hle
  have hsq : ‖v - μs‖ ^ 2 = ∑ j, (outVec d y j - μs j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hv j]
  have h0 : 0 ≤ ‖v - μs‖ := norm_nonneg _
  have : ‖v - μs‖ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ h0 hle 2
  linarith

/-- **The union bound for `alg` at the frozen bad event.** As `alg_bad_le` with
`Bad = {y | α² < ∑ (outVec d y j - μ⋆ j)²}`, where for every good sketch and every good radius the
decoder output has the coordinates of a vector `decV θ` whose error event `¬ ‖decV θ - μ⋆‖ ≤ α`
has sampler mass at most `p_samp` (the form of `sampler_decode_utility`). -/
theorem alg_outBad_le {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (x : Inst) (c : Cst)
    (hc : C.cst x.1 x.2.1 x.2.2.length = c) (hv : C.valid x.1 x.2.2.length = true)
    (hs : shapeOK x = true)
    {d : ℕ} (μs : Vec d) (α : ℝ)
    (Gsk : Set Sk) (Brad : Sk → Set ℚ) {p_sk p_rad p_samp : ℝ≥0∞}
    (hsk : (C.skLaw c x.1.2.1).toOuterMeasure Gskᶜ ≤ p_sk)
    (hrad : ∀ sk ∈ Gsk, ((C.law₁ c (x.2.2.map (C.norm c)) sk).bind fun j₁ =>
        (C.law₂ c (x.2.2.map (C.norm c)) sk j₁).map (C.Lhat c j₁)).toOuterMeasure (Brad sk) ≤
      p_rad)
    (hsamp : ∀ sk ∈ Gsk, ∀ j₁ j₂, C.Lhat c j₁ j₂ ∉ Brad sk →
      ∃ decV : List ℚ → Vec d,
        (∀ θ j, decV θ j = outVec d (C.dec c sk (C.Lhat c j₁ j₂) θ) j) ∧
        (HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂),
          x.2.2.map (C.norm c))).toOuterMeasure {θ | ¬ ‖decV θ - μs‖ ≤ α} ≤ p_samp) :
    (lawOf (alg C) coinsN x).toOuterMeasure {y | α ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2} ≤
      p_sk + p_rad + p_samp := by
  refine alg_bad_le C coinsN hN x c hc hv hs Gsk Brad _ hsk hrad ?_
  intro sk hsk' j₁ j₂ hL
  obtain ⟨decV, hdec, hle⟩ := hsamp sk hsk' j₁ j₂ hL
  refine le_trans (PMF.toOuterMeasure_mono _ fun θ hθ => ?_) hle
  exact outBad_sub μs α _ (decV θ) (hdec θ) hθ.1

/-- Three budgets of `β/8` sum to at most `β/2`. -/
theorem three_eighths_le_half {β : ℝ} (hβ : 0 ≤ β) {p_sk p_rad p_samp : ℝ≥0∞}
    (h₁ : p_sk = ENNReal.ofReal (β / 8)) (h₂ : p_rad ≤ ENNReal.ofReal (β / 8))
    (h₃ : p_samp ≤ ENNReal.ofReal (β / 8)) :
    p_sk + p_rad + p_samp ≤ ENNReal.ofReal (β / 2) := by
  have h8 : 0 ≤ β / 8 := by positivity
  calc p_sk + p_rad + p_samp
      ≤ ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 8) := by
        rw [h₁]
        gcongr
    _ = ENNReal.ofReal (3 * β / 8) := by
        rw [← ENNReal.ofReal_add h8 h8, ← ENNReal.ofReal_add (by positivity) h8]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (β / 2) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The algorithm's utility budget.** `alg_outBad_le` with `p_sk = β/8`, `p_rad ≤ β/8` and
`p_samp ≤ β/8`: the output is bad with probability at most `3β/8 ≤ β/2`. -/
theorem alg_outBad_le_half {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (x : Inst) (c : Cst)
    (hc : C.cst x.1 x.2.1 x.2.2.length = c) (hv : C.valid x.1 x.2.2.length = true)
    (hs : shapeOK x = true)
    {d : ℕ} (μs : Vec d) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (Gsk : Set Sk) (Brad : Sk → Set ℚ) {p_rad p_samp : ℝ≥0∞}
    (hp_rad : p_rad ≤ ENNReal.ofReal (β / 8)) (hp_samp : p_samp ≤ ENNReal.ofReal (β / 8))
    (hsk : (C.skLaw c x.1.2.1).toOuterMeasure Gskᶜ ≤ ENNReal.ofReal (β / 8))
    (hrad : ∀ sk ∈ Gsk, ((C.law₁ c (x.2.2.map (C.norm c)) sk).bind fun j₁ =>
        (C.law₂ c (x.2.2.map (C.norm c)) sk j₁).map (C.Lhat c j₁)).toOuterMeasure (Brad sk) ≤
      p_rad)
    (hsamp : ∀ sk ∈ Gsk, ∀ j₁ j₂, C.Lhat c j₁ j₂ ∉ Brad sk →
      ∃ decV : List ℚ → Vec d,
        (∀ θ j, decV θ j = outVec d (C.dec c sk (C.Lhat c j₁ j₂) θ) j) ∧
        (HKMNScore.lawOf C.S C.coinsS ((c, sk, C.Lhat c j₁ j₂),
          x.2.2.map (C.norm c))).toOuterMeasure {θ | ¬ ‖decV θ - μs‖ ≤ α} ≤ p_samp) :
    (lawOf (alg C) coinsN x).toOuterMeasure {y | α ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2} ≤
      ENNReal.ofReal (β / 2) :=
  (alg_outBad_le C coinsN hN x c hc hv hs μs α Gsk Brad hsk hrad hsamp).trans
    (three_eighths_le_half hβ rfl hp_rad hp_samp)

/-! ### The sketch law as the uniform law of the signs -/

/-- The sign pattern read from coins: `σ i j` is the coin at position `j + d i`
(`finProdFinEquiv (i, j)`), `false` past the end. -/
def signsOf (m d : ℕ) (l : List Bool) : Fin m → Fin d → Bool :=
  fun i j => l.getD (finProdFinEquiv (i, j) : ℕ) false

/-- Reading the signs from `m·d` coins is an equivalence `(Fin (m·d) → Bool) ≃ (Fin m → Fin d → Bool)`
on exact-length coin strings. -/
def signsEquiv (m d : ℕ) : (Fin (m * d) → Bool) ≃ (Fin m → Fin d → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem signsOf_ofFn (m d : ℕ) (r : Fin (m * d) → Bool) :
    signsOf m d (List.ofFn r) = signsEquiv m d r := by
  funext i j
  have h := (finProdFinEquiv (i, j)).isLt
  simp only [finProdFinEquiv_apply_val] at h
  simp [signsOf, signsEquiv, Equiv.arrowCongr, List.getD_eq_getElem?_getD, h]
  rfl

/-- `m·d` fair coins give the uniform law on sign patterns. -/
theorem coins_map_signsOf (m d : ℕ) :
    (MaxCut.coins (m * d)).map (signsOf m d) =
      Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin d → Bool) := by
  rw [MaxCut.coins, PMF.map_comp]
  have e : (signsOf m d ∘ List.ofFn) = (signsEquiv m d : (Fin (m * d) → Bool) → _) :=
    funext (signsOf_ofFn m d)
  rw [e, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

open Classical in
/-- The uniform law on sign patterns, as an outer measure, is `signProb`. -/
theorem uniform_signs_toOuterMeasure (m d : ℕ) (G : Set (Fin m → Fin d → Bool)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin d → Bool)).toOuterMeasure G =
      signProb m d G := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, signProb, ENNReal.div_eq_inv_mul]
  simp only [Set.indicator_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The sketch law against `signProb`.** If the sketch is `toSk (signsOf (C.m c) d l)` on the
coins `l`, the sketch-law mass outside `Gsk` is `signProb` of the sign patterns whose sketch is
outside `Gsk`. -/
theorem skLaw_compl_eq_signProb {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (c : Cst) (d : ℕ)
    (toSk : (Fin (C.m c) → Fin d → Bool) → Sk)
    (hsk : ∀ l, C.sketch c l = toSk (signsOf (C.m c) d l)) (Gsk : Set Sk) :
    (C.skLaw c d).toOuterMeasure Gskᶜ = signProb (C.m c) d {σ | toSk σ ∉ Gsk} := by
  have e : C.sketch c = toSk ∘ signsOf (C.m c) d := funext hsk
  rw [Parts.skLaw, e, ← PMF.map_comp, PMF.toOuterMeasure_map_apply, coins_map_signsOf,
    uniform_signs_toOuterMeasure]
  rfl

open Classical in
/-- `signProb` is monotone. -/
theorem signProb_mono {m d : ℕ} {G G' : Set (Fin m → Fin d → Bool)} (h : G ⊆ G') :
    signProb m d G ≤ signProb m d G' := by
  unfold signProb
  gcongr

end SparseMean.Assembly
